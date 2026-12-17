import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubringValuationBound
section
section
open IsLocalRing
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {R : Subalgebra Λ K} [IsLocalRing R]
  {S' B LL C : Type u} [CommRing S'] [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL]
  [Field C] [Algebra K C] (VC : ValuationSubring C) {ψ : S' →+* B} {ιK : K →+* LL} {φ : R →+* B}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.valuation_le_of_generatedSubring {a : S'} {z : Ideal S'} (hBz : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z ψ) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsUniquePrimeOver φ ψ)
    (hVm : ∀ x ∈ maximalIdeal R, VC.valuation (algebraMap K C x) < 1)
    (sg : @AlgHom K LL C _ _ _ ιK.toAlgebra _)
    (h1 : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, sg (algebraMap B LL b) ∈ VC)
    (h2 : ∀ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.maximalIdealComap φ ψ, VC.valuation (sg (algebraMap B LL b)) < 1) :
    (∀ b : B, sg (algebraMap B LL b) ∈ VC) ∧
      (∀ b ∈ maximalIdeal B, VC.valuation (sg (algebraMap B LL b)) < 1) := by
  letI : Algebra K LL := ιK.toAlgebra
  let f : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ →+* VC :=
    ((sg : LL →+* C).comp ((algebraMap B LL).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ).subtype)).codRestrict VC h1
  have hf : ∀ b, (f b : C) = sg (algebraMap B LL b) := fun b => rfl
  let P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) := (maximalIdeal VC).comap f
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hmemP : ∀ b, b ∈ P ↔ VC.valuation (sg (algebraMap B LL b)) < 1 := fun b => by
    show f b ∈ maximalIdeal VC ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]; rfl
  have hsgφ : ∀ x : R, sg (algebraMap B LL (φ x)) = algebraMap K C x := fun x => by
    rw [hφ.1 x]; exact sg.commutes (x : K)
  have hR : ∀ x : R, (⟨φ x, Subring.subset_closure (Or.inl ⟨x, rfl⟩)⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ P ↔ x ∈ maximalIdeal R := by
    intro x
    constructor
    · intro hx
      by_contra hxm
      have hu : IsUnit x := by
        by_contra hnu; exact hxm ((mem_maximalIdeal x).2 hnu)
      have hu' : IsUnit (f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring φ ψ x)) := (hu.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.leftToGeneratedSubring φ ψ)).map f
      exact (mem_maximalIdeal _).1 hx hu'
    · intro hx
      rw [hmemP]
      show VC.valuation (sg (algebraMap B LL (φ x))) < 1
      rw [hsgφ]; exact hVm x hx
  have hUP := hU P hP hR
  have hnot : ∀ m : S', m ∉ z → IsUnit (f ⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩) := fun m hm => by
    have : (⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∉ P := by
      rw [hUP]; exact fun h => hm ((hBz.2.2.2.1 m).1 h)
    by_contra hnu
    exact this ((mem_maximalIdeal _).2 hnu)
  have key : ∀ b : B, ∃ (y m : S') (hm : m ∉ z), ψ m * b = ψ y ∧
      sg (algebraMap B LL b) = ((f ⟨ψ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ y⟩ * ↑((hnot m hm).unit⁻¹) : VC) : C) := by
    intro b
    obtain ⟨y, m, hm, e⟩ := hBz.2.1 b
    refine ⟨y, m, hm, e, ?_⟩
    have hu := hnot m hm
    have e2 : ((f ⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩ : VC) : C) * sg (algebraMap B LL b) = (f ⟨ψ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ y⟩ : C) := by
      rw [hf, hf]; show sg (algebraMap B LL (ψ m)) * _ = sg (algebraMap B LL (ψ y))
      rw [← map_mul, ← map_mul, e]
    have e3 : ((↑(hu.unit⁻¹) : VC) : C) * ((f ⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩ : VC) : C) = 1 := by
      rw [← Subring.coe_mul (s := VC.toSubring)]
      have : (↑(hu.unit⁻¹) : VC) * f ⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩ = 1 := by
        exact hu.val_inv_mul
      exact congrArg (fun t : VC => (t : C)) this
    calc sg (algebraMap B LL b) = ((↑(hu.unit⁻¹) : VC) : C) * (((f ⟨ψ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ m⟩ : VC) : C) *
          sg (algebraMap B LL b)) := by rw [← mul_assoc, e3, one_mul]
      _ = _ := by rw [e2, mul_comm]; rfl
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · obtain ⟨y, m, hm, -, hk⟩ := key b
    rw [hk]; exact SetLike.coe_mem _
  · obtain ⟨y, m, hm, e, hk⟩ := key b
    have hy : (⟨ψ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ y⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) ∈ P := by
      rw [hUP]; show ψ y ∈ maximalIdeal B
      rw [← e]; exact Ideal.mul_mem_left _ _ hb
    have hy' : f ⟨ψ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ y⟩ ∈ maximalIdeal VC := hy
    have : f ⟨ψ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.right_mem_generatedSubring φ ψ y⟩ * ↑((hnot m hm).unit⁻¹) ∈ maximalIdeal VC := Ideal.mul_mem_right _ _ hy'
    rw [ValuationSubring.valuation_lt_one_iff] at this
    rw [hk]; exact this
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.prod_pow_eq_prod_orderEmbOfFin {M : Type*} [CommMonoid M] {n : ℕ} (xs : Finset (Fin n)) (f : Fin n → M) (e : Fin n → ℕ)
    (he : ∀ l, l ∉ xs → e l = 0) :
    ∏ l, f l ^ e l = ∏ i : Fin xs.card, f (xs.orderEmbOfFin rfl i) ^ e (xs.orderEmbOfFin rfl i) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun l _ hl => by rw [he l hl, pow_zero])]
  have hmap : Finset.univ.map (xs.orderEmbOfFin rfl).toEmbedding = xs := by
    ext l
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem xs rfl i
    · intro hl
      have : l ∈ Set.range (xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hl
      exact this
  conv_lhs => rw [← hmap]
  rw [Finset.prod_map]
  rfl

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedSubringValuationBound
