import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.Denominators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesAlgebras
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ReesTensorEquivalence
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.SpansOverBaseChange
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.BaseChangeOfWeightedCentres
universe u

open TensorProduct AddMonoidAlgebra

section

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ} (φK : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
  (hφ : φK.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)).comp (MvPolynomial.map (algebraMap A B)))
include hφ

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_weightedFactor (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom φK hφ) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 𝔡 d D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor (𝔞.map (algebraMap A B)) (𝔡.map (algebraMap A B)) d D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_add, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_ofIdeal, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_span, Set.image_singleton, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_variable φK hφ,
    Ideal.map_pow, Ideal.map_mul]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_weightedCenter (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom φK hφ) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) =
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔠.map (algebraMap A B)) (𝔞.map (algebraMap A B)) (fun D => (𝔡 D).map (algebraMap A B)) d := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_ofIdeal, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_prod]
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_weightedFactor φK hφ]

end

section

variable {A : Type u} [CommRing A] {r : ℕ}

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule (A : Type u) [CommRing A] (r : ℕ) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  Subalgebra.toSubmodule (IsScalarTower.toAlgHom A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).range

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule (I : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) I ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := by
  rintro _ ⟨a, -, rfl⟩
  exact ⟨MvPolynomial.C a, by simp [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)]⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.span_le_polynomialSubmodule (D : Fin r) (k : ℕ) : Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable (A := A) D ^ k} ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact ⟨MvPolynomial.X D ^ k, by simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable]⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.add_le_polynomialSubmodule {N₁ N₂ : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (h₁ : N₁ ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r) (h₂ : N₂ ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r) :
    N₁ + N₂ ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := by
  rw [Submodule.add_eq_sup]; exact sup_le h₁ h₂

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.weightedCenter_le_polynomialSubmodule (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := by
  have hD : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 (𝔡 D) d D ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := by
    intro D
    unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
    have h1 : Submodule.span A {_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable (A := A) D} ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := by simpa using _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.span_le_polynomialSubmodule (A := A) D 1
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.add_le_polynomialSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.add_le_polynomialSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.add_le_polynomialSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule _) ?_) ?_) ?_
    · exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule _) h1
    · exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.span_le_polynomialSubmodule D 3)
    · exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule _) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.span_le_polynomialSubmodule D 4)
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule _) ?_
  exact Finset.prod_induction _ (fun N => N ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r) (fun _ _ h₁ h₂ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule _ h₁ h₂)
    (Submodule.one_le.2 (Subalgebra.one_mem _)) (fun D _ => hD D)

end

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.exists_tensor_equiv [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] (φK : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)
    (hφ : φK.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)).comp (MvPolynomial.map (algebraMap A B)))
    (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r))
    (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) IS)
    (hQB : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔠.map (algebraMap A B)) (𝔞.map (algebraMap A B))
      (fun D => (𝔡 D).map (algebraMap A B)) d) (IS.map (algebraMap A B))) :
    ∃ Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra,
      ∀ (ν : ℕ × ℕ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hx : x ∈ Q.piece ν) (b : B),
        ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ)) =
          AddMonoidAlgebra.single ν (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) b * φK x) := by
  classical
  set φ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom φK hφ with hφdef
  let Nν : ℕ × ℕ → Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) := fun ν => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ ν.2
  have hbc : ∀ ν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B φ (Nν ν) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔠.map (algebraMap A B)) (𝔞.map (algebraMap A B))
      (fun D => (𝔡 D).map (algebraMap A B)) d ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (IS.map (algebraMap A B)) ^ ν.2 := by
    intro ν
    simp only [Nν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_pow, hφdef, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_weightedCenter φK hφ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_ofIdeal]
  have hmem : ∀ ν x, x ∈ Q.piece ν ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Nν ν) x := fun ν x => by
    rw [← SetLike.mem_coe, hQ.2 ν]; rfl
  have hmemB : ∀ ν y, y ∈ QB.piece ν ↔ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B φ (Nν ν)) y := fun ν y => by
    rw [hbc, ← SetLike.mem_coe, hQB.2 ν]; rfl
  let g : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) →ₐ[A] AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ) :=
    AddMonoidAlgebra.mapAlgHom (ℕ × ℕ) φ
  let ρ : B ⊗[A] AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) →ₐ[B] AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ) :=
    Algebra.TensorProduct.lift (Algebra.ofId B _) g (fun _ _ => Commute.all _ _)
  let Φ0 : B ⊗[A] Q.bigradedAlgebra →ₐ[B] AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ) :=
    ρ.comp (Algebra.TensorProduct.map (AlgHom.id B B) Q.bigradedAlgebra.val)
  have hρt : ∀ (b : B) f, ρ (b ⊗ₜ f) = algebraMap B _ b * g f := fun b f => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have halg : ∀ (b : B) (ν : ℕ × ℕ) (c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r),
      algebraMap B (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ)) b * single ν c = single ν (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) b * c) := by
    intro b ν c
    rw [← Algebra.smul_def, smul_single, Algebra.smul_def]
  have hΦ0t : ∀ (b : B) (f : Q.bigradedAlgebra), Φ0 (b ⊗ₜ f) = algebraMap B _ b * g f := fun b f => by
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hρt]; rfl
  have hΦ0 : ∀ ν x (hx : x ∈ Q.piece ν) (b : B), Φ0 (b ⊗ₜ Q.generator hx) = single ν (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) b * φ x) := by
    intro ν x hx b
    rw [hΦ0t, ← halg]
    congr 1
    show g (single ν x) = _
    simp [g]
  have hψK : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_injective φK hφ
  have hρinj : Function.Injective ρ := by
    refine _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.tensor_monoidAlgebra_injective ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ : B ⊗[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →ₐ[B] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) : B ⊗[A] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) hψK
      (ρ : B ⊗[A] AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ) →+ AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (ℕ × ℕ)) ?_
    intro b f ν
    show (ρ (b ⊗ₜ f)).coeff ν = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ (b ⊗ₜ f.coeff ν)
    rw [hρt, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul]
    simp [g, Algebra.smul_def, hφdef, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionAlgHom_apply]
  have hΦ0inj : Function.Injective Φ0 := by
    have hfl := Module.Flat.lTensor_preserves_injective_linearMap (M := B) (Q.bigradedAlgebra.val.toLinearMap)
      Subtype.val_injective
    have key : ∀ t, Algebra.TensorProduct.map (AlgHom.id B B) Q.bigradedAlgebra.val t =
        LinearMap.lTensor B Q.bigradedAlgebra.val.toLinearMap t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul b a => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro s t hst
    apply hfl
    rw [← key, ← key]
    exact hρinj hst
  have hg : ∀ f ∈ Q.bigradedAlgebra, g f ∈ QB.bigradedAlgebra := by
    intro f hf
    have hle : Q.bigradedAlgebra ≤ (QB.bigradedAlgebra.restrictScalars A).comap g := by
      show Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), x ∈ Q.piece ν ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x} ≤ _
      apply Algebra.adjoin_le
      rintro _ ⟨ν, x, hx, rfl⟩
      show g (single ν x) ∈ QB.bigradedAlgebra
      have h1 : g (single ν x) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν (φ x) := by simp [g, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial]
      rw [h1]
      exact QB.bigradedMonomial_mem ((hmemB ν _).2 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.integralOverSubmodule_baseChange φ ((hmem ν x).1 hx)))
    exact hle hf
  have hrange_le : Φ0.range ≤ QB.bigradedAlgebra := by
    intro z hz
    obtain ⟨t, rfl⟩ := (AlgHom.mem_range Φ0).1 hz
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul b f =>
      rw [hΦ0t]
      exact QB.bigradedAlgebra.mul_mem (QB.bigradedAlgebra.algebraMap_mem b) (hg f f.2)
    | add x y hx hy =>
      rw [map_add]; exact add_mem (hx (AlgHom.mem_range_self _ _)) (hy (AlgHom.mem_range_self _ _))
  have hfP : ∀ p : MvPolynomial (Fin r) A, ∃ q : MvPolynomial (Fin r) B,
      φ (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) p) = algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) q := fun p => ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.fractionHom_algebraMap φK hφ p⟩
  have hNle : ∀ ν, Nν ν ≤ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.polynomialSubmodule A r := fun ν =>
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mul_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.pow_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.weightedCenter_le_polynomialSubmodule 𝔠 𝔞 𝔡 d) _)
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.pow_le_toSubmodule _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.ofIdeal_le_polynomialSubmodule IS) _)
  have hle_range : QB.bigradedAlgebra ≤ Φ0.range := by
    show Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r), y ∈ QB.piece ν ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y} ≤ _
    apply Algebra.adjoin_le
    rintro _ ⟨ν, y, hy, rfl⟩
    have hy' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange B φ (Nν ν)) y := (hmemB ν y).1 hy
    have hyi : IsIntegral (MvPolynomial (Fin r) B) y :=
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.isIntegral_of_integralOverSubmodule (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.baseChange_le_range (P := MvPolynomial (Fin r) A) φ hfP (hNle ν)) hy'
    have hyr : y ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ).range := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_range_tensorFractionHom φK hφ hyi
    have hys : y ∈ Submodule.span B (φ '' {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Nν ν) x}) :=
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.mem_span_of_integralOverSubmodule φ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom φK hφ) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.tensorFractionHom_tmul φK hφ) hψK (Nν ν) hy' hyr
    have hP : ∀ z ∈ Submodule.span B (φ '' {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (Nν ν) x}), single ν z ∈ Φ0.range := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨x, hx, rfl⟩ := hz
        have hxM : x ∈ Q.piece ν := (hmem ν x).2 hx
        refine (AlgHom.mem_range Φ0).2 ⟨1 ⊗ₜ Q.generator hxM, ?_⟩
        rw [hΦ0, map_one, one_mul]
      | zero => rw [single_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [single_add]; exact add_mem hx hy
      | smul b x _ hx =>
        rw [Algebra.smul_def, ← halg]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) hx
    exact hP y hys
  have heq : Φ0.range = QB.bigradedAlgebra := le_antisymm hrange_le hle_range
  refine ⟨(AlgEquiv.ofInjective Φ0 hΦ0inj).trans (Subalgebra.equivOfEq _ _ heq), ?_⟩
  intro ν x hx b
  exact hΦ0 ν x hx b

end

end

section

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.smooth_baseChange : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataSmoothBaseChange.{u} := by
  intro k _ A B _ _ _ _ _ _ _ _ _ r 𝔠 𝔞 IS 𝔡 d φK hφ Q QB hQ hQB
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.exists_tensor_equiv φK hφ 𝔠 𝔞 IS 𝔡 d Q QB hQ hQB

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothBaseChange.BaseChangeOfWeightedCentres
