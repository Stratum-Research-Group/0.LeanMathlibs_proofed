import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.PolynomialReesDatum
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.BaseChange
universe u

section

open scoped nonZeroDivisors

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.map_mem_nonZeroDivisors_of_smooth {A B' : Type u} [CommRing A] [CommRing B'] (f : A →+* B') (hf : f.Smooth) {x : A} (hx : x ∈ A⁰) :
    f x ∈ B'⁰ := by
  let _ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom f
  have : Algebra.Smooth A B' := hf
  have h : IsSMulRegular B' (algebraMap A B' x) := (Module.Flat.isSMulRegular_of_nonZeroDivisors hx).of_flat
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  exact h (show f x • y = f x • 0 by rw [smul_eq_mul, smul_zero, mul_comm]; exact hy)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_mem_nonZeroDivisors_map_of_smooth {A B' : Type u} [CommRing A] [CommRing B'] (f : A →+* B') (hf : f.Smooth) {I : Ideal A}
    (h : ∃ x ∈ I, x ∈ A⁰) : ∃ x ∈ I.map f, x ∈ B'⁰ := by
  obtain ⟨x, hxI, hx0⟩ := h
  exact ⟨f x, Ideal.mem_map_of_mem f hxI, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.map_mem_nonZeroDivisors_of_smooth f hf hx0⟩

variable (k : Type u) [Field k] {A B' : Type u} [CommRing A] [CommRing B'] [Algebra k A] [Algebra k B']
  [Algebra.FiniteType k A] [IsReduced A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.polynomialRees_baseChange (hBC : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataSmoothBaseChange.{u}) (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d) (c : A →ₐ[k] B') (hc : (c : A →+* B').Smooth)
    (φ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)
    (hφ : φ.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)).comp (MvPolynomial.map (c : A →+* B')))
    (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)) (hQB : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData QB (𝔞.map c) (𝔟.map c) (IS.map c) (fun D => (𝔡 D).map c) d) :
    letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (c : A →+* B'); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB := by
  let _ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (c : A →+* B')
  have : Algebra.Smooth A B' := hc
  have : IsScalarTower k A B' := IsScalarTower.of_algebraMap_eq fun x => (c.commutes x).symm
  have hQB' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData QB (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule ((𝔟 ^ 1 * IS ^ 1).map (algebraMap A B')) (𝔞.map (algebraMap A B'))
      (fun D => (𝔡 D).map (algebraMap A B')) d) (IS.map (algebraMap A B')) := by
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow]
    exact hQB
  have hΦ := hBC k A B' (𝔟 ^ 1 * IS ^ 1) 𝔞 IS 𝔡 d φ hφ Q QB hQ hQB'
  refine ⟨RingHom.ext fun x => ?_, ?_, hΦ⟩
  · have h1 := RingHom.congr_fun hφ (MvPolynomial.C x)
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.map_C] at h1
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), MvPolynomial.algebraMap_eq, h1,
      ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rfl
  · rw [hQB.1, hQ.1]
    rfl

variable [PerfectField k] [Algebra.FiniteType k B'] [IsReduced B']

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_reesData_baseChange (hBC : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataSmoothBaseChange.{u}) (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d) (ha : ∃ x ∈ 𝔞, x ∈ A⁰) (hb : ∃ x ∈ 𝔟, x ∈ A⁰)
    (hs : ∃ x ∈ IS, x ∈ A⁰) (c₁ c₂ : A →ₐ[k] B') (hc₁ : (c₁ : A →+* B').Smooth) (hc₂ : (c₂ : A →+* B').Smooth)
    (h𝔞 : 𝔞.map c₁ = 𝔞.map c₂) (h𝔟 : 𝔟.map c₁ = 𝔟.map c₂) (hIS : IS.map c₁ = IS.map c₂)
    (h𝔡 : ∀ D, (𝔡 D).map c₁ = (𝔡 D).map c₂) (φ₁ φ₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)
    (hφ₁ : φ₁.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)).comp (MvPolynomial.map (c₁ : A →+* B')))
    (hφ₂ : φ₂.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      (algebraMap (MvPolynomial (Fin r) B') (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)).comp (MvPolynomial.map (c₂ : A →+* B'))) :
    ∃ QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r), (letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (c₁ : A →+* B'); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ₁ Q QB) ∧
      (letI := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.algebraOfRingHom (c₂ : A →+* B'); _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ₂ Q QB) ∧
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum QB (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule ((𝔟.map c₁) ^ 1 * (IS.map c₁) ^ 1) (𝔞.map c₁) (fun D => (𝔡 D).map c₁) d) (IS.map c₁) := by
  have hE := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_normalized B' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule ((𝔟.map c₁) ^ 1 * (IS.map c₁) ^ 1) (𝔞.map c₁) (fun D => (𝔡 D).map c₁) d)
    (IS.map c₁)
  refine hE.elim fun QB hQB => ⟨QB, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.polynomialRees_baseChange k hBC 𝔞 𝔟 IS 𝔡 d Q hQ c₁ hc₁ φ₁ hφ₁ QB hQB, ?_, ?_⟩
  · have h𝔡' : (fun D => (𝔡 D).map c₁) = (fun D => (𝔡 D).map c₂) := funext h𝔡
    have hQB₂ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData QB (𝔞.map c₂) (𝔟.map c₂) (IS.map c₂) (fun D => (𝔡 D).map c₂) d := by
      rw [← h𝔞, ← h𝔟, ← hIS, ← h𝔡']; exact hQB
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.polynomialRees_baseChange k hBC 𝔞 𝔟 IS 𝔡 d Q hQ c₂ hc₂ φ₂ hφ₂ QB hQB₂
  · exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.reesDatum_polynomial k (𝔞.map c₁) (𝔟.map c₁) (IS.map c₁) (fun D => (𝔡 D).map c₁) d QB hQB
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_mem_nonZeroDivisors_map_of_smooth _ hc₁ ha) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_mem_nonZeroDivisors_map_of_smooth _ hc₁ hb) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_mem_nonZeroDivisors_map_of_smooth _ hc₁ hs)

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.BaseChange
