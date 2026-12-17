import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.TaylorFirstOrder
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
open AlgebraicGeometry CategoryTheory Matrix

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_mul_eq_sum_submatrix {R : Type*} [CommRing R] {c n' : ℕ} (Z : Matrix (Fin c) (Fin n') R)
    (Cm : Matrix (Fin n') (Fin c) R) :
    (Z * Cm).det = ∑ σ : Fin c → Fin n', (∏ k, Cm (σ k) k) * (Z.submatrix id σ).det := by
  classical
  simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_sorted_of_injective {c n' : ℕ} (σ : Fin c → Fin n') (hσ : Function.Injective σ) :
    ∃ (F : Fin c → Fin n') (π : Equiv.Perm (Fin c)), StrictMono F ∧ ∀ k, σ k = F (π k) := by
  classical
  set s := Finset.univ.image σ
  have hs : s.card = c := by rw [Finset.card_image_of_injective _ hσ]; simp
  let e := s.orderIsoOfFin hs
  have hmem : ∀ k, σ k ∈ s := fun k => Finset.mem_image_of_mem σ (Finset.mem_univ k)
  let g : Fin c → Fin c := fun k => e.symm ⟨σ k, hmem k⟩
  have hg : Function.Injective g := by
    intro a b h
    have := congrArg (fun x => ((e x : s) : Fin n')) h
    simp only [g, OrderIso.apply_symm_apply] at this
    exact hσ this
  refine ⟨fun k => ((e k : s) : Fin n'),
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg), ?_, ?_⟩
  · intro a b hab
    exact e.strictMono hab
  · intro k
    simp [g]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_submatrix_sort {R : Type*} [CommRing R] {c n' : ℕ} (Z : Matrix (Fin c) (Fin n') R)
    (σ F : Fin c → Fin n') (π : Equiv.Perm (Fin c)) (h : ∀ k, σ k = F (π k)) :
    (Z.submatrix id σ).det = (Equiv.Perm.sign π : R) * (Z.submatrix id F).det := by
  have : Z.submatrix id σ = (Z.submatrix id F).submatrix id π := by
    ext a k
    simp [h]
  rw [this, det_permute']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_submatrix_eq_zero_of_not_injective {R : Type*} [CommRing R] {c n' : ℕ} (Z : Matrix (Fin c) (Fin n') R)
    (σ : Fin c → Fin n') (hσ : ¬ Function.Injective σ) : (Z.submatrix id σ).det = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, σ a = σ b ∧ a ≠ b := by
    by_contra hc
    exact hσ fun a b h => by_contra fun hne => hc ⟨a, b, h, hne⟩
  exact det_zero_of_column_eq hne fun k => by simp [hab]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_sub_mem {R : Type*} [CommRing R] {c : ℕ} (I : Ideal R) (P Q : Matrix (Fin c) (Fin c) R)
    (h : ∀ a b, P a b - Q a b ∈ I) : P.det - Q.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
include hD

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ 0 = 0 :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).2.2.2.2.1 0).mpr (zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul (x y : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ y :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_add_le (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ y) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).2.2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_le_iff (x : WittVector p O) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ≤ Vp.v c ↔ x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).2.2.2.1 x c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_teichmuller (c : O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (WittVector.teichmuller p c) = Vp.v c :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).1 c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_of_isUnit {w : WittVector p O} (hw : IsUnit w) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ w = 1 :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).2.2.2.2.2.2.2.2.2.1 w hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_congr {x y : WittVector p O} (h : x - y ∈ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ y :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hD).2.2.2.2.2.2.1 x y h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) (B : NNReal)
    (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (f i) ≤ B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hD]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_add_le Vp hD _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (∏ i ∈ s, f i) ≤ 1 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_le_one Vp hD _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sign_mul {c : ℕ} (π : Equiv.Perm (Fin c)) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((Equiv.Perm.sign π : WittVector p O) * x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_of_isUnit Vp hD, one_mul]
  exact (Equiv.Perm.sign π).isUnit.map (Int.castRingHom _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_det_mul_le {c n' : ℕ} (Z : Matrix (Fin c) (Fin n') (WittVector p O))
    (Cm : Matrix (Fin n') (Fin c) (WittVector p O)) (B : NNReal)
    (h : ∀ σ : Fin c → Fin n', Function.Injective σ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ ((∏ k, Cm (σ k) k) * (Z.submatrix id σ).det) ≤ B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (Z * Cm).det ≤ B := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_mul_eq_sum_submatrix]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sum_le Vp hD
  intro σ _
  by_cases hσ : Function.Injective σ
  · exact h σ hσ
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.det_submatrix_eq_zero_of_not_injective Z σ hσ, mul_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_zero Vp hD]
    exact zero_le

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
